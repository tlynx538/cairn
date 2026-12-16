FROM python:3.12-slim
WORKDIR /app
COPY pyproject.toml ./
COPY cairn ./cairn
# readable for the unprivileged user whatever the umask of the machine that copied the files
RUN chmod -R a+rX . && pip install --no-cache-dir . && useradd -r -u 10001 cairn
USER cairn
EXPOSE 8780
CMD ["python", "-m", "cairn.server"]
